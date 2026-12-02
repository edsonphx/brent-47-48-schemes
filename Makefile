.PHONY: verify paper
verify:
	bash verify.sh

paper:
	latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
