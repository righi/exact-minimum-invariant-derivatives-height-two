# nanoda_cfg CONFIG EXPORT PP_OUT DECLS...: nanoda configuration; unpermitted axioms are a hard error
# (copied from the reproduce-clean.sh of an earlier, separate Lean formalization by the same author, NANODA_THREADS=16)
nanoda_cfg() {
  local cfg=$1 exp=$2 pp=$3; shift 3
  local ppd; ppd=$(for d in "$@"; do printf '"%s",' "$d"; done); ppd=${ppd%,}
  : > "$pp"
  cat > "$cfg" <<EOF
{
 "export_file_path": "$exp",
 "use_stdin": false,
 "num_threads": 16,
 "stack_size_bytes": 268435456,
 "permitted_axioms": ["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error": true,
 "nat_extension": true,
 "string_extension": true,
 "pp_declars": [$ppd],
 "pp_output_path": "$pp",
 "pp_to_stdout": false,
 "pp_options": {"all": false,"explicit": false,"universes": false,"notation": true,"proofs": false,"indent": 2,"width": 100,"declar_sep": "\n\n"},
 "print_success_message": true
}
EOF
}
