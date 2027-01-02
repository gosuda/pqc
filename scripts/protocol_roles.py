"""Read the straight-line role subset emitted by tools/ctaudit/cmd/go2pv, not its comments or declarations."""

import re


def require(condition: bool, detail: str) -> None:
    if not condition:
        raise ValueError(f'bad model binding: {detail}')


def role_body(text: str, name: str) -> list[str]:
    starts = list(re.finditer(r'^let ' + name + r'\([^)]*\)\s*=', text, re.M))
    require(len(starts) == 1, name)
    body = re.split(r'^(?:let |process\b)', text[starts[0].end():], maxsplit=1, flags=re.M)[0]
    # Domain strings in this subset use dots and alphanumerics. Decode only
    # the generator's hex escapes inside DOM_ identifiers.
    def decode(match):
        return re.sub(r'_([0-9a-f]{2})', lambda m: chr(int(m[1], 16)), match[1])
    body = re.sub(r'\bDOM_([a-zA-Z0-9_]+)', decode, body)
    return [re.sub(r'\s+', '', ln) for ln in body.splitlines() if ln.strip()]


MIX = {
    'sha512(dh_es)': 'es', 'ss_sr1': 'static 0', 'ss_sr2': 'static 1', 'isk': 'isk',
    'sha512(dh_ee)': 'ee', 'sha512(dh_se)': 'se', 'ss_ei1': 'PQ 0', 'ss_ei2': 'PQ 1',
    'ks': 'sym', 'ss_si1': 'PQ 0', 'ss_si2': 'PQ 1',
}


# The same serialized fields feed each peer's transcript. The model abstracts
# length prefixes and uses named tuples instead of concatenated bytes.
HASH_INPUTS = {
    'IK_F1A': '(hdr,yi,ei_pub)',
    'IK_F1B': '(ek1_pub,ek2_pub,ct_sr1)',
    'IK_F1B2': 'ct_sr2',
    'IK_F1C': 'f1_outer',
    'IK_F2A': '(yr,er_pub,ct_ei1,ct_ei2)',
    'MODE': 'mode_bytes(mode)',
    'IK_F2S': '(ct_si1,ct_si2)',
    'IK_F2C': 'f2_outer',
}

def ik_role(lines: list[str]) -> list[str]:
    events = []
    h, ck = 'h0', 'ck0'
    keys = {}
    for line in lines:
        if m := re.fullmatch(r'let(\w+)=mix_h\((\S+?),LBL_(\w+),(\w+),(.+)\)in', line):
            require(m[4] == h and HASH_INPUTS.get(m[3]) == m[5], line)
            h = m[1]
            events.append('hash ' + m[3].lower().replace('_', '.') + ' ' + m[2])
        elif m := re.fullmatch(r'let(\w+)=mix_k\((\w+),(.+)\)in', line):
            require(m[2] == ck and m[3] in MIX, line)
            ck = m[1]
            if m[3] == 'ss_ei1':
                events.append('ephemeral PQ')
            if m[3] == 'ss_si1':
                events.append('static PQ')
            events.extend(['mix ' + MIX[m[3]], 'extract'])
        elif m := re.fullmatch(r'let(\w+)=derive_key_iv\(([^,]+),LBL_IK_(\w+),(\w+),(\w+)\)in', line):
            require((m[4], m[5]) == (ck, h) and m[1] not in keys, line)
            keys[m[1]] = m[3]
            events.append(f'derive ik.{m[3].lower()} {m[2]}')
        elif m := re.search(r'=hs_(seal|open)\((?:\w+,)?(k_f\w+),([^,]+),LBL_IK_(\w+)[,)]', line):
            require(keys.pop(m[2], None) == m[4] and m[3] == 'gosuda.pqc.ctx.cascade.hs.v3', line)
            events.append(m[1])
        elif m := re.search(r'=confirm_tag\(([^,]+),ROLE_R1,(\w+),(\w+)\)in$', line):
            require((m[2], m[3]) == (ck, h), line)
            events.append('confirm r1 ' + m[1])
        elif line == 'ifgot_confirm_r=want_confirm_rthen':
            events.append('verify r1')
        elif m := re.fullmatch(r'let(k[ir]2[ir])=hkdf_tr\(([^,]+),(\w+),(\w+)\)in', line):
            require((m[3], m[4]) == (ck, h), line)
            if m[1] == 'ki2r':
                events.append('split ' + m[2])
            else:
                require(m[1] == 'kr2i' and events and events[-1].startswith('split '), line)
                events[-1] += ' ' + m[2]
        elif re.search(r'=(mix_h|mix_k|derive_key_iv|hs_seal|hs_open|confirm_tag|hkdf_tr)\(', line):
            raise ValueError(f'unrecognized IK operation: {line}')
    require(not keys, 'unconsumed envelope key')
    return events


FRAMES = {'Data': 0, 'Final': 1, 'Rekey': 2, 'Delegate': 3}


def stream_role(lines: list[str]) -> list[str]:
    events = []
    nonces, frames = {}, {}
    chain = None
    for i, line in enumerate(lines):
        if m := re.fullmatch(r'letkeyMaterial0=streamInit\(([^,]+),streamHeader,streamKey\)in', line):
            events.append('init ' + m[1])
        elif m := re.fullmatch(r'letchain(0|Delegate|Data|Final)=sha3_512\(\(([^,]+),(.+)\)\)in', line):
            kind, domain, body = m.groups()
            if kind == '0':
                events.append('chain0 ' + domain)
            else:
                suffix = 'digestDelegate,sigDelegate' if kind == 'Delegate' else 'sig' + kind
                require(body == f'{chain},{suffix}', line)
                events.append(('chain delegate ' if kind == 'Delegate' else 'chain chunk ') + domain)
            chain = 'chain' + kind
        elif m := re.fullmatch(r'letdigestDelegate=sha3_512\(\(([^,]+),chain0,hFinal,pkHash,senderVK,SIG_ALG,ephVK\)\)in', line):
            events.append('delegate ' + m[1])
        elif m := re.fullmatch(r'letdigest(Data|Final)=sha3_512\(\(([^,]+),(\w+),CHUNK(\d+),FT_(\w+),sha3_512\(\w+\)\)\)in', line):
            require(m[3] == chain and m[5] == m[1].upper(), line)
            events.append(f'digest {FRAMES[m[1]]} {m[4]} {m[2]}')
        elif m := re.fullmatch(r'letsig(\w+)=sign\(([^,]+),digest\1,(senderSK|ephSK)\)in', line):
            kind = 'delegate' if m[1] == 'Delegate' or m[3] == 'ephSK' else 'direct'
            require(m[1] != 'Delegate' or m[3] == 'senderSK', line)
            events.append(f'sign {kind} {m[2]}')
        elif m := re.fullmatch(r'ifverify\(sig(\w+),([^,]+),digest\1,(senderVK|ephVK)\)=truethen', line):
            require(m[1] != 'Delegate' or m[3] == 'senderVK', line)
            role = 'delegate' if m[1] == 'Delegate' else 'chunk ' + str(m[3] == 'ephVK').lower()
            events.append(f'verify {role} {m[2]}')
        elif m := re.fullmatch(r'letnonce(\w+)=frameNonce\(noncePrefix(\d+),SEQ(\d+),FT_(\w+)\)in', line):
            require(m[4] == m[1].upper() and m[1] not in nonces, line)
            nonces[m[1]] = (m[2], m[3])
        elif m := re.fullmatch(r'letaad(\w+)=\(EPOCH(\d+),SEQ(\d+),FT_(\w+),(.+)\)in', line):
            require(m[4] == m[1].upper() and nonces.pop(m[1], None) == (m[2], m[3]), line)
            length = {'Rekey': 'ZERO_LENGTH', 'Delegate': 'DELEGATE_LENGTH'}.get(m[1], 'length' + m[1])
            first = ',streamHeader,userAAD' if m[2] == m[3] == '0' else ''
            require(m[5] == length + first, line)
            frames[m[1]] = (m[2], m[3])
        elif m := re.search(r'=aead_(enc|dec)\((?:ct(\w+),)?key(\d+),nonce(\w+),\(gosuda\.pqc\.stream\.ctx\.v3,aad\4\)', line):
            kind = m[4]
            require(kind in frames and m[2] == (kind if m[1] == 'dec' else None), line)
            epoch, seq = frames.pop(kind)
            require(epoch == m[3], line)
            empty = kind == 'Rekey'
            if empty:
                require(line.endswith(',EMPTY_PAYLOAD)in') if m[1] == 'enc'
                        else lines[i+1:i+2] == ['ifptRekey=EMPTY_PAYLOADthen'], line)
            events.append(f'frame {FRAMES[kind]} {epoch} {seq} {str(empty).lower()}')
        elif m := re.fullmatch(r'letkeyMaterial1=streamRekey\(([^,]+),key0,noncePrefix0,EPOCH(\d+),SEQ(\d+)\)in', line):
            events.append(f'rotate {m[2]} {m[3]} {m[1]}')
        elif line == 'iftail=EMPTY_TAILthen':
            events.append('eof')
        elif m := re.match(r'event(Data|Final)Accepted\(', line):
            events.append(f'emit {FRAMES[m[1]]}')
        elif re.search(r'=(aead_enc|aead_dec|streamRekey|streamInit|sign|sha3_512|frameNonce)\(|^ifverify\(', line):
            raise ValueError(f'unrecognized stream operation: {line}')
    require(not frames and not nonces, 'unused frame inputs')
    return events


def sealbox_stream_role(lines: list[str]) -> list[str]:
    events = []
    nonces, frames = {}, {}
    for i, line in enumerate(lines):
        if m := re.fullmatch(r'letck0=h4\(([^,]+),SUITE_ID,h0,psk\)in', line):
            events.append('ck0_psk ' + m[1])
        elif m := re.fullmatch(r'letckFinal=kdf_psk_final_ck\(([^,]+),ck2,h1,psk\)in', line):
            events.append('psk_final ' + m[1])
        elif m := re.fullmatch(r'letstreamKey=derive_stream_root\(([^,]+),ckFinal,h1\)in', line):
            events.append('stream_root ' + m[1])
        elif m := re.fullmatch(r'letkeyMaterial0=streamInit\(([^,]+),streamHeader,streamKey\)in', line):
            events.append('init ' + m[1])
        elif m := re.fullmatch(r'letnonce(\w+)=frameNonce\(noncePrefix(\d+),SEQ(\d+),FT_(\w+)\)in', line):
            require(m[4] == m[1].upper() and m[1] not in nonces, line)
            nonces[m[1]] = (m[2], m[3])
        elif m := re.fullmatch(r'letaad(\w+)=\(EPOCH(\d+),SEQ(\d+),FT_(\w+),(.+)\)in', line):
            require(m[4] == m[1].upper() and nonces.pop(m[1], None) == (m[2], m[3]), line)
            length = 'ZERO_LENGTH' if m[1] == 'Rekey' else 'length' + m[1]
            first = ',streamHeader,userAAD' if m[2] == m[3] == '0' else ''
            require(m[5] == length + first, line)
            frames[m[1]] = (m[2], m[3])
        elif m := re.search(r'=aead_(enc|dec)\((?:ct(\w+),)?key(\d+),nonce(\w+),\(gosuda\.pqc\.stream\.ctx\.v3,aad\4\)', line):
            kind = m[4]
            require(kind in frames and m[2] == (kind if m[1] == 'dec' else None), line)
            epoch, seq = frames.pop(kind)
            require(epoch == m[3], line)
            empty = kind == 'Rekey'
            if empty:
                require(line.endswith(',EMPTY_PAYLOAD)in') if m[1] == 'enc'
                        else lines[i+1:i+2] == ['ifptRekey=EMPTY_PAYLOADthen'], line)
            events.append(f'frame {FRAMES[kind]} {epoch} {seq} {str(empty).lower()}')
        elif m := re.fullmatch(r'letkeyMaterial1=streamRekey\(([^,]+),key0,noncePrefix0,EPOCH(\d+),SEQ(\d+)\)in', line):
            events.append(f'rotate {m[2]} {m[3]} {m[1]}')
        elif line == 'iftail=EMPTY_TAILthen':
            events.append('eof')
        elif re.search(r'=(streamRekey|streamInit|derive_stream_root|kdf_psk_final_ck|frameNonce)\(', line):
            raise ValueError(f'unrecognized sealbox stream operation: {line}')
    require(not frames and not nonces, 'unused sealbox stream frame inputs')
    return events


def check_roles(text: str, model: str) -> dict[str, list[str]]:
    body = re.sub(r'\(\*.*?\*\)', '', text, flags=re.S)
    if model.startswith('cascade_'):
        return {name: ik_role(role_body(body, name)) for name in ('Initiator', 'Responder')}
    if model == 'sealbox_stream':
        return {name: sealbox_stream_role(role_body(body, name)) for name in ('SenderPSK', 'RecipientPSK')}
    return {name: stream_role(role_body(body, name)) for name in ('Sender', 'Recipient')}
