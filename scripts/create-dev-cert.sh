#!/usr/bin/env bash
# Creates the self-signed code signing certificate ("haluz Dev") used to sign both macOS release
# bottle binaries (`codesign`) and Windows release executables (`Set-AuthenticodeSignature` +
# timestamp) in `.github/workflows/release.yml` via secrets `SIGNING_CERT_P12` and
# `SIGNING_CERT_PASSWORD`.
#
# Why: one long-lived certificate keeps a consistent designated requirement / signer identity
# across releases instead of ad-hoc or unsigned binaries. The certificate is an end entity
# (CA:false) limited to code signing, valid for 10 years, and saved encrypted into git-ignored
# `secrets/haluz-dev.p12` without overwriting an existing file.
#
# Usage: scripts/create-dev-cert.sh [path.p12]
set -euo pipefail

ROOT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
P12="${1:-$ROOT_DIR/secrets/haluz-dev.p12}"
CN="haluz Dev"

if [[ -e "$P12" ]]; then
    echo "$P12 already exists; not overwriting it" >&2
    exit 1
fi

# Asked, never defaulted or printed: a known password makes a copied .p12 worthless as a secret.
read -rsp 'Password for the .p12: ' pass
echo
read -rsp 'Same password again: ' again
echo
if [[ -z "$pass" ]]; then
    echo "An empty password is not allowed." >&2
    exit 1
fi
if [[ "$pass" != "$again" ]]; then
    echo "The passwords differ." >&2
    exit 1
fi

umask 077
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

cat > "$WORK/openssl.cnf" <<EOF
[req]
distinguished_name = dn
prompt = no
x509_extensions = ext
[dn]
CN = $CN
[ext]
basicConstraints = critical, CA:false
keyUsage = critical, digitalSignature
extendedKeyUsage = critical, codeSigning
subjectKeyIdentifier = hash
EOF

# The base system's LibreSSL on purpose: its .p12 encryption is accepted by both macOS `security import`
# and Windows .NET `X509Certificate2`.
/usr/bin/openssl req -x509 -newkey rsa:4096 -nodes -days 3650 -config "$WORK/openssl.cnf" \
    -keyout "$WORK/key.pem" -out "$WORK/cert.pem" 2>/dev/null
mkdir -p "$(dirname -- "$P12")"
HALUZ_P12_PASS="$pass" /usr/bin/openssl pkcs12 -export -name "$CN" \
    -inkey "$WORK/key.pem" -in "$WORK/cert.pem" -passout env:HALUZ_P12_PASS -out "$P12"

/usr/bin/openssl x509 -in "$WORK/cert.pem" -noout -subject -enddate -fingerprint -sha256
cat <<EOF

Created $P12 (valid for both macOS codesign and Windows Authenticode).
Back it up somewhere safe, then store it as the release secrets:
  base64 -i "$P12" | gh secret set SIGNING_CERT_P12 --repo PixCZ/haluz
  gh secret set SIGNING_CERT_PASSWORD --repo PixCZ/haluz
EOF
