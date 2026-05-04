#!/bin/bash
input="$1"
output="${input%.md}.pdf"
basename=$(basename "$output")

pandoc "$input" -o "$output" \
  --pdf-engine=lualatex \
  -H ../header.tex \
  -M filename="$basename"
