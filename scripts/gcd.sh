#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# End Lean's own option parsing before a signed shift can be mistaken for a flag.
exec lake env lean --run -- Main.lean "$@"
