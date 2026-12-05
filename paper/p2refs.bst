%% p2refs.bst -- minimal BibTeX style for this paper.
%% Written for this paper (not derived from any other .bst); licence as the
%% surrounding LaTeX source (CC BY 4.0).
%%
%% * The citation label is the `shorthand' field, so that labels are exactly
%%   those of the manuscript ([Al], [BK], [K81], ...).
%% * Entries are printed in database order (use \nocite{*}); no sorting.
%% * Output: Names, \emph{Title}, Note.   `authornote' is appended to the names.
%%   All fields are printed verbatim (no case changes, no name reformatting
%%   beyond "A and B" -> "A, B").

ENTRY
  { author authornote title note shorthand }
  {}
  { label }

INTEGERS { nameptr numnames namesleft len longest }
STRINGS { s t longlabel }

FUNCTION {not}
{   { #0 }
    { #1 }
  if$
}

FUNCTION {format.names}
{ 's :=
  #1 'nameptr :=
  s num.names$ 'numnames :=
  numnames 'namesleft :=
  ""
    { namesleft #0 > }
    { s nameptr "{ff~}{vv~}{ll}{, jj}" format.name$ 't :=
      nameptr #1 >
        { ", " * t * }
        { t * }
      if$
      nameptr #1 + 'nameptr :=
      namesleft #1 - 'namesleft :=
    }
  while$
}

FUNCTION {set.label}
{ shorthand empty$
    { cite$ 'label := }
    { shorthand 'label := }
  if$
}

FUNCTION {output.entry}
{ newline$
  "\bibitem[" label * "]{" * cite$ * "}" * write$
  newline$
  author empty$
    { "" }
    { author format.names
      authornote empty$
        'skip$
        { " " * authornote * }
      if$
      ", " *
    }
  if$
  title empty$
    'skip$
    { "\emph{" * title * "}" * }
  if$
  note empty$
    { "." * }
    { ", " * note * }
  if$
  write$
  newline$
}

FUNCTION {misc} { output.entry }
FUNCTION {default.type} { output.entry }

READ

ITERATE {set.label}

FUNCTION {init.longest}
{ #0 'longest :=
  "" 'longlabel :=
}

FUNCTION {find.longest}
{ label text.length$ 'len :=
  len longest >
    { len 'longest :=
      label 'longlabel :=
    }
    'skip$
  if$
}

EXECUTE {init.longest}
ITERATE {find.longest}

FUNCTION {begin.bib}
{ preamble$ empty$
    'skip$
    { preamble$ write$ newline$ }
  if$
  "\begin{thebibliography}{" longlabel * "}" * write$
  newline$
}

EXECUTE {begin.bib}

ITERATE {call.type$}

FUNCTION {end.bib}
{ newline$
  "\end{thebibliography}" write$
  newline$
}

EXECUTE {end.bib}
