"""Lexical helpers for the generated CryptoVerif oracle dialect."""

import re

TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|[A-Za-z_]\w*|<-R|:=|<=|\S')


class Reader:
    def __init__(self, tokens: list[str], pos: int, scope: str) -> None:
        self.tokens = tokens
        self.pos = pos
        self.scope = scope

    def take(self, statement: str) -> list[str]:
        expected = TOKEN.findall(statement)
        end = self.pos + len(expected)
        got = self.tokens[self.pos:end]
        if got != expected:
            raise ValueError(f"{self.scope}: expected {statement}")
        self.pos = end
        return got


def active(text: str) -> str:
    """Remove nested comments without joining tokens or discarding line breaks."""
    parts = []
    start = depth = 0
    for token in re.finditer(r'\(\*|\*\)', text):
        if token[0] == '(*':
            if depth == 0:
                parts.append(text[start:token.start()])
                start = token.start()
            depth += 1
        else:
            if not depth:
                raise ValueError('unmatched CryptoVerif comment terminator')
            depth -= 1
            if depth == 0:
                parts.append(' ' + '\n' * text.count('\n', start, token.end()))
                start = token.end()
    if depth:
        raise ValueError('unterminated CryptoVerif comment')
    parts.append(text[start:])
    return re.sub(r'[ \t]+', ' ', ''.join(parts))
