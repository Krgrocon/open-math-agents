#!/usr/bin/env bash
set -euo pipefail
archive="${RUNNER_TEMP}/registry-lean-4.33.1.tar.zst"
directory="${RUNNER_TEMP}/registry-lean-4.33.1"
checksum="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
if [[ ! -f "$archive" ]]; then
  curl --fail --location --retry 3 --output "$archive.pending" \
    https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
  mv "$archive.pending" "$archive"
fi
printf '%s  %s\n' "$checksum" "$archive" | sha256sum --check --status
mkdir -p "$directory"
tar --zstd -xf "$archive" --strip-components=1 -C "$directory"
echo "$directory/bin" >> "$GITHUB_PATH"
"$directory/bin/lean" --version
