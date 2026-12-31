$( Fixed logical basis for lean2zfc. The rule statements and labels follow
   the public-domain set.mm conventions. Here the derived logic rules
   are trusted inference schemas. No input certificate supplies a rule. $)
$c wff setvar class |- ( ) -> <-> /\ \/ -. A. E. e. = T. F. $.
$v ph ps ch th ta x y z w v u A B C D $.
wph $f wff ph $.
wps $f wff ps $.
wch $f wff ch $.
wth $f wff th $.
wta $f wff ta $.
vx $f setvar x $.
vy $f setvar y $.
vz $f setvar z $.
vw $f setvar w $.
vv $f setvar v $.
vu $f setvar u $.
cA $f class A $.
cB $f class B $.
cC $f class C $.
cD $f class D $.
wn $a wff -. ph $.
wi $a wff ( ph -> ps ) $.
${
min $e |- ph $.
maj $e |- ( ph -> ps ) $.
ax-mp $a |- ps $.
$}
${
a1i.1 $e |- ph $.
a1i $a |- ( ps -> ph ) $.
$}
${
mpd.1 $e |- ( ph -> ps ) $.
mpd.2 $e |- ( ph -> ( ps -> ch ) ) $.
mpd $a |- ( ph -> ch ) $.
$}
${
imim2i.1 $e |- ( ph -> ps ) $.
imim2i $a |- ( ( ch -> ph ) -> ( ch -> ps ) ) $.
$}
${
syl.1 $e |- ( ph -> ps ) $.
syl.2 $e |- ( ps -> ch ) $.
syl $a |- ( ph -> ch ) $.
$}
id $a |- ( ph -> ph ) $.
${
notnotrd.1 $e |- ( ph -> -. -. ps ) $.
notnotrd $a |- ( ph -> ps ) $.
$}
wb $a wff ( ph <-> ps ) $.
${
sylib.1 $e |- ( ph -> ps ) $.
sylib.2 $e |- ( ps <-> ch ) $.
sylib $a |- ( ph -> ch ) $.
$}
${
biimpd.1 $e |- ( ph -> ( ps <-> ch ) ) $.
biimpd $a |- ( ph -> ( ps -> ch ) ) $.
$}
${
mpbi.min $e |- ph $.
mpbi.maj $e |- ( ph <-> ps ) $.
mpbi $a |- ps $.
$}
${
sylibr.1 $e |- ( ph -> ps ) $.
sylibr.2 $e |- ( ch <-> ps ) $.
sylibr $a |- ( ph -> ch ) $.
$}
biid $a |- ( ph <-> ph ) $.
biidd $a |- ( ph -> ( ps <-> ps ) ) $.
${
bitri.1 $e |- ( ph <-> ps ) $.
bitri.2 $e |- ( ps <-> ch ) $.
bitri $a |- ( ph <-> ch ) $.
$}
${
imbi12d.1 $e |- ( ph -> ( ps <-> ch ) ) $.
imbi12d.2 $e |- ( ph -> ( th <-> ta ) ) $.
imbi12d $a |- ( ph -> ( ( ps -> th ) <-> ( ch -> ta ) ) ) $.
$}
${
imbi12i.1 $e |- ( ph <-> ps ) $.
imbi12i.2 $e |- ( ch <-> th ) $.
imbi12i $a |- ( ( ph -> ch ) <-> ( ps -> th ) ) $.
$}
wa $a wff ( ph /\ ps ) $.
df-an $a |- ( ( ph /\ ps ) <-> -. ( ph -> -. ps ) ) $.
${
ex.1 $e |- ( ( ph /\ ps ) -> ch ) $.
ex $a |- ( ph -> ( ps -> ch ) ) $.
$}
dfbi2 $a |- ( ( ph <-> ps ) <-> ( ( ph -> ps ) /\ ( ps -> ph ) ) ) $.
simpl $a |- ( ( ph /\ ps ) -> ph ) $.
simpr $a |- ( ( ph /\ ps ) -> ps ) $.
${
jca.1 $e |- ( ph -> ps ) $.
jca.2 $e |- ( ph -> ch ) $.
jca $a |- ( ph -> ( ps /\ ch ) ) $.
$}
wo $a wff ( ph \/ ps ) $.
df-or $a |- ( ( ph \/ ps ) <-> ( -. ph -> ps ) ) $.
wal $a wff A. x ph $.
cv $a class x $.
wceq $a wff A = B $.
wtru $a wff T. $.
tru $a |- T. $.
trud $a |- ( ph -> T. ) $.
wfal $a wff F. $.
falim $a |- ( F. -> ph ) $.
dfnot $a |- ( -. ph <-> ( ph -> F. ) ) $.
wex $a wff E. x ph $.
df-ex $a |- ( E. x ph <-> -. A. x -. ph ) $.
${
ax-gen.1 $e |- ph $.
ax-gen $a |- A. x ph $.
$}
${
alimi.1 $e |- ( ph -> ps ) $.
alimi $a |- ( A. x ph -> A. x ps ) $.
$}
${
albii.1 $e |- ( ph <-> ps ) $.
albii $a |- ( A. x ph <-> A. x ps ) $.
$}
${
eximi.1 $e |- ( ph -> ps ) $.
eximi $a |- ( E. x ph -> E. x ps ) $.
$}
${
$d x ph $.
albidv.1 $e |- ( ph -> ( ps <-> ch ) ) $.
albidv $a |- ( ph -> ( A. x ps <-> A. x ch ) ) $.
$}
${
$d x ph $.
alrimiv.1 $e |- ( ph -> ps ) $.
alrimiv $a |- ( ph -> A. x ps ) $.
$}
${
$d x y $.
$d x ps $.
spvv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
spvv $a |- ( A. x ph -> ps ) $.
$}
equid $a |- x = x $.
wcel $a wff A e. B $.
${
$d y ph $.
$d x ps $.
cbvalv.1 $e |- ( x = y -> ( ph <-> ps ) ) $.
cbvalv $a |- ( A. x ph <-> A. y ps ) $.
$}
eqidd $a |- ( ph -> A = A ) $.
${
eqeq12d.1 $e |- ( ph -> A = B ) $.
eqeq12d.2 $e |- ( ph -> C = D ) $.
eqeq12d $a |- ( ph -> ( A = C <-> B = D ) ) $.
$}
${
eleq12d.1 $e |- ( ph -> A = B ) $.
eleq12d.2 $e |- ( ph -> C = D ) $.
eleq12d $a |- ( ph -> ( A e. C <-> B e. D ) ) $.
$}

$( Fixed set axioms. The letters in a disjoint group must stay distinct.
   Separation and Replacement allow the domain as a parameter. $)
${
$d x y z w $.
ax-ext $a |- ( A. z ( z e. x <-> z e. y ) -> x = y ) $.
ax-nul $a |- E. x A. y -. y e. x $.
z-pair $a |- E. z A. w ( w e. z <-> ( w = x \/ w = y ) ) $.
z-union $a |- E. y A. z ( z e. y <-> E. w ( w e. x /\ z e. w ) ) $.
z-power $a |- E. y A. z ( z e. y <-> A. w ( w e. z -> w e. x ) ) $.
ax-inf2 $a |- E. x ( E. y ( y e. x /\ A. z -. z e. y ) /\
  A. y ( y e. x -> E. z ( z e. x /\ A. w ( w e. z <-> ( w e. y \/ w = y ) ) ) ) ) $.
ax-reg $a |- ( E. y y e. x -> E. y ( y e. x /\ A. z ( z e. y -> -. z e. x ) ) ) $.
$}
${
$d x y z $.
$d y ph $.
z-sep $a |- E. y A. x ( x e. y <-> ( x e. z /\ ph ) ) $.
$}
${
$d x y z w $.
$d z ph $.
z-rep $a |- ( A. x ( x e. w -> E. z A. y ( ph -> y = z ) ) ->
  E. z A. y ( y e. z <-> E. x ( x e. w /\ ph ) ) ) $.
$}
