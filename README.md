# McPTS: Building Verified Proof Checkers for Extensions of Pure Type Systems

McPTS is a tool to generate verified, runnable typechecker for systems of the PTS* framework, which aims to study extensions of pure type systems in a principled, modular manner.
This project can be instantiated by specifying a PTS* signature, along with a proof that it is
predicative, functional, and decidable.  From there, it provides an executable, to which we can feed a program in the
associated PTS* to check whether this program has the specified type. McPTS is implemented
and verified in Rocq. More specifically, we proved that the typechecking algorithm extracted
from Rocq is sound and complete: a program passes typechecker if and only if it is a well-typed
program in the associated PTS*.

McPTS includes three case studies, for MiniML, a variant of LF, and a version of Martin-Löf type theory with a full cumulative universe hierarchy.
All three verified type checkers are extracted separately in their respective locations in 'theories/CaseStudies'.

McPTS is a fork of [McTT](https://github.com/Beluga-lang/McTT), a project with similar goals, but specialized to a variant of Martin-Löf type theory with a full cumulative universe hierarchy.

## Dependencies

* [OCaml](https://ocaml.org/) 5.4.0
* [Menhir](http://cambium.inria.fr/~fpottier/menhir/) 20260209
* [Coq-Menhirlib](https://gitlab.inria.fr/fpottier/menhir/-/tree/master/coq-menhirlib) 20260209
* [Rocq](https://coq.inria.fr/) 9.1.1
* [Rocq-Equations](https://github.com/mattam82/Coq-Equations) 1.3

We recommend to install dependencies in the following way:

```bash
# setup OPAM switch
opam update
opam switch create rocq-9.1.1 5.4.0
opam switch rocq-9.1.1
eval $(opam env)


# install dependencies
opam repo add coq-released https://coq.inria.fr/opam/released
opam install -y dune
opam install -y --deps-only .
dune build mcpts.opam
opam pin -y add rocq-core 9.1.1
```

## Build from source

Use the toplevel `make` to build the whole project, either only the proofs or the proofs and extraction of three examples of verified compilers (from the root directory):

```bash
# Make only proofs
make
# Make proofs and extract compilers
make extract
```

Makefile will try to find out the number of your CPU cores and parallel as much as
possible.

Once `make` finishes, you can run any of the extracted compiler.
The names of the executable are `mcpts_miniml`, `mcpts_lf`, and `mcpts_mlttcumul`.
For example:

```bash
dune exec mcpts_mlttcumul theories/CaseStudies/MLTTCumul/examples/let-nary.mltt
```