.PHONY: verify verify-graph paper
verify-graph:
	python3 certificates/dps48/verify_graph.py

verify: verify-graph
	bash reproduce.sh

paper:
	latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
