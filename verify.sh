#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
lake build
lake build Flow8.Verification
