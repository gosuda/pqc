import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.security.SecureRandom;
import java.util.Arrays;
import java.util.Base64;
import java.util.Locale;

import org.bouncycastle.crypto.AsymmetricCipherKeyPair;
import org.bouncycastle.crypto.AsymmetricCipherKeyPairGenerator;
import org.bouncycastle.crypto.SecretWithEncapsulation;
import org.bouncycastle.crypto.Signer;
import org.bouncycastle.crypto.agreement.X448Agreement;
import org.bouncycastle.crypto.generators.Ed448KeyPairGenerator;
import org.bouncycastle.crypto.generators.X448KeyPairGenerator;
import org.bouncycastle.crypto.params.AsymmetricKeyParameter;
import org.bouncycastle.crypto.params.Ed448KeyGenerationParameters;
import org.bouncycastle.crypto.params.X448KeyGenerationParameters;
import org.bouncycastle.crypto.signers.Ed448Signer;
import org.bouncycastle.pqc.crypto.mlkem.*;
import org.bouncycastle.pqc.crypto.mldsa.*;
import org.bouncycastle.pqc.crypto.slhdsa.*;
import org.bouncycastle.util.io.pem.PemObject;
import org.bouncycastle.util.io.pem.PemReader;
import org.bouncycastle.util.io.pem.PemWriter;

public final class Counterpart {
    private static final SecureRandom RANDOM = new SecureRandom();

    private static final class InvalidSignature extends Exception {}

    private static boolean classical(String algorithm) {
        return algorithm.equals("Ed448") || algorithm.equals("X448");
    }

    private static AsymmetricCipherKeyPair generate(String algorithm) throws ReflectiveOperationException {
        AsymmetricCipherKeyPairGenerator generator;
        switch (algorithm) {
        case "ML-KEM-512", "ML-KEM-768", "ML-KEM-1024" -> {
            MLKEMParameters p = switch (algorithm) {
                case "ML-KEM-512" -> MLKEMParameters.ml_kem_512;
                case "ML-KEM-768" -> MLKEMParameters.ml_kem_768;
                default -> MLKEMParameters.ml_kem_1024;
            };
            generator = new MLKEMKeyPairGenerator();
            generator.init(new MLKEMKeyGenerationParameters(RANDOM, p));
        }
        case "ML-DSA-44", "ML-DSA-65", "ML-DSA-87" -> {
            MLDSAParameters p = switch (algorithm) {
                case "ML-DSA-44" -> MLDSAParameters.ml_dsa_44;
                case "ML-DSA-65" -> MLDSAParameters.ml_dsa_65;
                default -> MLDSAParameters.ml_dsa_87;
            };
            generator = new MLDSAKeyPairGenerator();
            generator.init(new MLDSAKeyGenerationParameters(RANDOM, p));
        }
        case "Ed448" -> {
            generator = new Ed448KeyPairGenerator();
            generator.init(new Ed448KeyGenerationParameters(RANDOM));
        }
        case "X448" -> {
            generator = new X448KeyPairGenerator();
            generator.init(new X448KeyGenerationParameters(RANDOM));
        }
        default -> {
            if (!algorithm.startsWith("SLH-DSA-")) {
                throw new IllegalArgumentException("unknown algorithm");
            }
            String field = algorithm.substring(8).toLowerCase(Locale.ROOT).replace('-', '_');
            SLHDSAParameters p = (SLHDSAParameters) SLHDSAParameters.class.getField(field).get(null);
            generator = new SLHDSAKeyPairGenerator();
            generator.init(new SLHDSAKeyGenerationParameters(RANDOM, p));
        }
        }
        return generator.generateKeyPair();
    }

    private static byte[] loadKey(Path path, String label, boolean pem) throws Exception {
        if (!pem) {
            return Files.readAllBytes(path);
        }
        try (var reader = new PemReader(Files.newBufferedReader(path))) {
            var obj = reader.readPemObject();
            if (obj == null || !obj.getType().equals(label) || reader.readPemObject() != null) {
                throw new IllegalArgumentException("expected one " + label + " block");
            }
            return obj.getContent();
        }
    }

    private static void saveKey(Path path, String label, boolean pem, byte[] der) throws Exception {
        try {
            if (pem) {
                try (var writer = new PemWriter(Files.newBufferedWriter(path))) {
                    writer.writeObject(new PemObject(label, der));
                }
            } else {
                Files.write(path, der);
            }
        } finally {
            Arrays.fill(der, (byte) 0);
        }
    }

    private static AsymmetricKeyParameter privateKey(String algorithm, Path path, boolean pem) throws Exception {
        var der = loadKey(path, "PRIVATE KEY", pem);
        try {
            return classical(algorithm) ? org.bouncycastle.crypto.util.PrivateKeyFactory.createKey(der)
                    : org.bouncycastle.pqc.crypto.util.PrivateKeyFactory.createKey(der);
        } finally {
            Arrays.fill(der, (byte) 0);
        }
    }

    private static AsymmetricKeyParameter publicKey(String algorithm, Path path, boolean pem) throws Exception {
        var der = loadKey(path, "PUBLIC KEY", pem);
        return classical(algorithm) ? org.bouncycastle.crypto.util.PublicKeyFactory.createKey(der)
                : org.bouncycastle.pqc.crypto.util.PublicKeyFactory.createKey(der);
    }

    private static void emit(String algorithm, String material, Path pub, Path prv, boolean pem) throws Exception {
        var keys = generate(algorithm);
        var sk = keys.getPrivate();
        int format = switch (material) {
            case "seed-only" -> MLKEMPrivateKeyParameters.SEED_ONLY;
            case "expanded-only" -> MLKEMPrivateKeyParameters.EXPANDED_KEY;
            case "both" -> MLKEMPrivateKeyParameters.BOTH;
            case "fixed" -> -1;
            default -> throw new IllegalArgumentException("unknown private format");
        };
        if (sk instanceof MLKEMPrivateKeyParameters p) {
            sk = p.getParametersWithFormat(format);
        } else if (sk instanceof MLDSAPrivateKeyParameters p) {
            sk = p.getParametersWithFormat(format);
        }
        var pk = keys.getPublic();
        if (classical(algorithm)) {
            saveKey(prv, "PRIVATE KEY", pem, org.bouncycastle.crypto.util.PrivateKeyInfoFactory.createPrivateKeyInfo(sk).getEncoded());
            saveKey(pub, "PUBLIC KEY", pem, org.bouncycastle.crypto.util.SubjectPublicKeyInfoFactory.createSubjectPublicKeyInfo(pk).getEncoded());
        } else {
            saveKey(prv, "PRIVATE KEY", pem, org.bouncycastle.pqc.crypto.util.PrivateKeyInfoFactory.createPrivateKeyInfo(sk).getEncoded());
            saveKey(pub, "PUBLIC KEY", pem, org.bouncycastle.pqc.crypto.util.SubjectPublicKeyInfoFactory.createSubjectPublicKeyInfo(pk).getEncoded());
        }
    }

    private static void signature(String algorithm, boolean signing, AsymmetricKeyParameter key, Path msg, Path sig) throws Exception {
        var message = Files.readAllBytes(msg);
        if (algorithm.startsWith("SLH-DSA-")) {
            var signer = new SLHDSASigner();
            signer.init(signing, key);
            if (signing) {
                Files.write(sig, signer.generateSignature(message));
            } else if (!signer.verifySignature(message, Files.readAllBytes(sig))) {
                throw new InvalidSignature();
            }
        } else {
            Signer signer = algorithm.equals("Ed448") ? new Ed448Signer(new byte[0]) : new MLDSASigner();
            signer.init(signing, key);
            signer.update(message, 0, message.length);
            if (signing) {
                Files.write(sig, signer.generateSignature());
            } else if (!signer.verifySignature(Files.readAllBytes(sig))) {
                throw new InvalidSignature();
            }
        }
    }

    private static void run(String[] a) throws Exception {
        String op = a[0];
        String algorithm = a[1];
        boolean pem = a[2].equals("PEM");
        Path dir = Path.of(a[4]);
        Path pub = dir.resolve("test-only-public");
        Path prv = dir.resolve("test-only-private");
        switch (op) {
        case "generate" -> emit(algorithm, a[3], pub, prv, pem);
        case "encapsulate" -> {
            SecretWithEncapsulation encaps = new MLKEMGenerator(RANDOM).generateEncapsulated(publicKey(algorithm, pub, pem));
            try {
                Files.write(Path.of(a[5]), encaps.getEncapsulation());
                saveSecret(Path.of(a[6]), encaps.getSecret());
            } finally {
                encaps.destroy();
            }
        }
        case "decapsulate" -> {
            var extractor = new MLKEMExtractor((MLKEMPrivateKeyParameters) privateKey(algorithm, prv, pem));
            byte[] ct = Files.readAllBytes(Path.of(a[5]));
            if (ct.length != extractor.getEncapsulationLength()) {
                throw new IllegalArgumentException("invalid encapsulation length");
            }
            saveSecret(Path.of(a[6]), extractor.extractSecret(ct));
        }
        case "sign" -> signature(algorithm, true, privateKey(algorithm, prv, pem), Path.of(a[5]), Path.of(a[6]));
        case "verify" -> signature(algorithm, false, publicKey(algorithm, pub, pem), Path.of(a[5]), Path.of(a[6]));
        case "agree" -> {
            var agreement = new X448Agreement();
            agreement.init(privateKey(algorithm, prv, pem));
            var secret = new byte[agreement.getAgreementSize()];
            agreement.calculateAgreement(publicKey(algorithm, Path.of(a[5]), pem), secret, 0);
            saveSecret(Path.of(a[6]), secret);
        }
        default -> throw new IllegalArgumentException("unknown operation");
        }
    }

    private static void saveSecret(Path path, byte[] secret) throws Exception {
        try {
            Files.write(path, secret);
        } finally {
            Arrays.fill(secret, (byte) 0);
        }
    }

    // Serve a sequence of calls in one JVM; each space-delimited field is base64 UTF-8.
    public static void main(String[] args) throws Exception {
        var decoder = Base64.getDecoder();
        try (var input = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.US_ASCII))) {
            for (String line; (line = input.readLine()) != null; ) {
                String[] fields = line.split(" ");
                for (int i = 0; i < fields.length; i++) {
                    fields[i] = new String(decoder.decode(fields[i]), StandardCharsets.UTF_8);
                }
                try {
                    run(fields);
                    System.out.println("ok");
                } catch (InvalidSignature rejection) {
                    System.out.println("invalid-signature");
                }
            }
        }
    }
}
