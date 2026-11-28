# Build with:  make        (needs Rocq 9.x and its standard library on PATH)
# Axiom report: make assumptions
all: CoqMakefile
	+$(MAKE) -f CoqMakefile all

CoqMakefile: _CoqProject
	rocq makefile -f _CoqProject -o CoqMakefile

assumptions: all
	rocq compile -Q . MW Assumptions.v

clean:
	@if [ -f CoqMakefile ]; then $(MAKE) -f CoqMakefile clean; fi
	rm -f CoqMakefile CoqMakefile.conf .CoqMakefile.d

.PHONY: all assumptions clean
