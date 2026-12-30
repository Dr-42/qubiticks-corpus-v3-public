# Standard-mathematics reference table

This file holds the verified standard-literature reference table for the v3 corpus.
Inside `Qubiticks/` cards the full DOI is NEVER written (Step 6\u2019s regex reads a raw
`10.xxxx` DOI as a decimal float literal); a card cites the compressed form
`Author (Year), Journal Vol, Page (DOI in docs/STANDARD_MATH_REFS.md)` or
`(Author Year, Journal, page)` instead.  Full DOIs live only here.

| Block(s) | Author (Year) | Journal, volume, pages | DOI |
|---|---|---|---|
| AT5 | Hylleraas (1929) | Z. Phys. 54, 347-366 | `10.1007/BF01375457` |
| AT5 | Breit (1929) | Phys. Rev. 34, 553-573 | `10.1103/PhysRev.34.553` |
| AT6 | Slater (1929) | Phys. Rev. 34, 1293-1322 | `10.1103/PhysRev.34.1293` |
| IT7 | Wigner (1937) | Phys. Rev. 51, 106-119 | `10.1103/PhysRev.51.106` |
| IT7 | Jaffe (1977) | Phys. Rev. Lett. 38, 195-198 | `10.1103/PhysRevLett.38.195` |
| IT7 | Harvey (1981) | Nucl. Phys. A 352, 326-342 | (no DOI recorded; cite journal/volume/page) |
| IT9 | Bohr & Wheeler (1939) | Phys. Rev. 56, 426-450 | `10.1103/PhysRev.56.426` |
| MO4 | Sugiura (1927) | Z. Phys. 45, 484-492 | (no DOI recorded; cite journal/volume/page) |
| MO4 | Finkelstein & Horowitz (1928) | Z. Phys. 48, 118-122 | `10.1007/BF01351582` |
| MO2, MO4 | Weinbaum (1933) | J. Chem. Phys. 1, 593-596 | `10.1063/1.1749333` |
| MO3 | Bent (1961) | Chem. Rev. 61, 275-311 | `10.1021/cr60211a005` |

| AT4 | Ihara (1966) | J. Math. Soc. Japan 18, 219-235 | `10.2969/jmsj/01830219` |
| AT4 | Mayer (1949) | Phys. Rev. 75, 1969-1970 | `10.1103/PhysRev.75.1969` |
| AT4 | Haxel, Jensen & Suess (1949) | Phys. Rev. 75, 1766 | `10.1103/PhysRev.75.1766` |
| BO5, HD4 | Gell-Mann (1962) | Phys. Rev. 125, 1067-1084 | `10.1103/PhysRev.125.1067` |
| BO5, HD4 | Okubo (1962) | Prog. Theor. Phys. 27, 949-966 | `10.1143/PTP.27.949` |
| BO5, HD4 | Gross & Wilczek (1973) | Phys. Rev. Lett. 30, 1343-1346 | `10.1103/PhysRevLett.30.1343` |
| BO5, HD4 | Politzer (1973) | Phys. Rev. Lett. 30, 1346-1349 | `10.1103/PhysRevLett.30.1346` |
| BO14 | Weisskopf (1939) | Phys. Rev. 56, 72-85 | `10.1103/PhysRev.56.72` |
| BO14 | Peskin & Schroeder (1995) | An Introduction to Quantum Field Theory, Westview Press, Ch. 7 (1-loop QED continuum-limit stress test at the C_q = 16 cutoff) | (book; no DOI) |
| QB6 | Kerr (1963) | Phys. Rev. Lett. 11, 237-238 | `10.1103/PhysRevLett.11.237` |
| QB6 | Buchdahl (1959) | Phys. Rev. 116, 1027-1034 | `10.1103/PhysRev.116.1027` |
| QB6 | Weinberg (1967) | Phys. Rev. Lett. 19, 1264-1266 | `10.1103/PhysRevLett.19.1264` |
| IT8 | PDG (2024) | Electroweak Review, Phys. Rev. D 110, 030001 (two-body kinematics / nuclear weak neutral charge) | (journal; no DOI recorded) |
| IT10 | Weizsaecker (1935) | Z. Phys. 96, 431-458 | `10.1007/BF01337700` |
| IT10 | Bethe & Bacher (1936) | Rev. Mod. Phys. 8, 82-229 | `10.1103/RevModPhys.8.82` |

## Notes

- Only the DOIs listed above are allowed in this table; no unverified DOI is recorded.
- Two entries (Harvey 1981; Sugiura 1927) are cited by author/journal/volume/page only and
  carry no DOI here.
- Cards inside `Qubiticks/` use the compressed form; `grep -n "10\.[0-9]" Qubiticks/` must be
  empty (Step 6 sentinel).
