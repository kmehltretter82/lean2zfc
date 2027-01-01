import Lean2ZFC.Source.Family
import Lean2ZFC.Source.Command

namespace Lean2ZFC.FamilyTests
open Lean PureZFC PureZFC.Formula Family

theorem noFin (f g : Fin 0 → Bool) : f = g := funext (fun x => Fin.elim0 x)
theorem finSelf (x : Fin 3) : x = x := rfl
theorem finApplied (x : Fin 0) : (Fin.elim0 x : Bool → Bool) true = true := Fin.elim0 x
theorem finProof (x : Fin 0) (h : True) : False := (Fin.elim0 x : True → False) h
def stepFin (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self _⟩
theorem stepVal (n : Nat) : (stepFin n).val = n := rfl
theorem castVal (n m : Nat) (h : n = m) (x : Fin n) : (Fin.cast h x).val = x.val := rfl
theorem atIndex (n : Nat) (f : Fin n → Nat) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
theorem repeated (n : Nat) (b : Bool) (i : Fin n) :
    (Vector.replicate n b).get i = b := Vector.getElem_replicate i.isLt
theorem external (A : Type) (n : Nat) (v : Vector A n) (i : Fin n) :
    (Vector.ofFn v.get).get i = v.get i := Vector.getElem_ofFn i.isLt
theorem sub (A : Type) (P : A → Prop) (x : A) (h : P x) :
    (⟨x, h⟩ : Subtype P).val = x := rfl
theorem length (A : Type) (n : Nat) (f : Fin n → A) :
    (List.ofFn f).length = n := List.length_ofFn
theorem related (A : Type) (r : A → A → Prop) (x y : A) (h : r x y) :
    Quot.mk r x = Quot.mk r y := Quot.sound h
theorem relatedSetoid (A : Type) (s : Setoid A) (x y : A) (h : s.r x y) :
    Quotient.mk s x = Quotient.mk s y := Quotient.sound h

#zfc_certify noFin
#zfc_certify finSelf
#zfc_certify finApplied
#zfc_certify finProof
#zfc_family stepVal
#zfc_family castVal
#zfc_family atIndex
#zfc_family repeated
#zfc_family external
#zfc_family sub
#zfc_family length
#zfc_family related
#zfc_family relatedSetoid

def examples : List (String × Problem) :=
  let P := Formula.mem 0 2
  let R := isApp 3 0 1
  let total : Formula := .all (.imp (.mem 0 1)
    (exs 1 [.eq 0 1, .mem 0 3, .all (.imp (.eq 0 2) (.eq 0 1))]))
  let fiber := alls 2 (.imp (.mem 1 2) (.imp (.eq 0 1) (binary stepFiber 2 1 0)))
  [("fin", ⟨2, [isOmega 0, .mem 1 0], .fin 0 1⟩),
   ("pi", ⟨2, [], .piData 0 1 stepFiber⟩),
   ("lambda", ⟨2, [total, fiber], .lambda 0 1 stepFiber (.eq 1 0)⟩),
   ("apply", ⟨4, [piGuard stepFiber 0 0 1 2, .mem 3 0], .apply 0 1 2 3 stepFiber⟩),
   ("step", ⟨2, [isOmega 0, .mem 1 0], .stepFin 0 1⟩),
   ("cast", ⟨3, [.eq 0 1, .mem 2 0], .castType 0 1 2⟩),
   ("get", ⟨4, [isFun 0 1 2, .mem 3 0], .get 0 1 2 3⟩),
   ("replicate", ⟨4, [.mem 2 1, .mem 3 0], .replicate 0 1 2 3⟩),
   ("subtype", ⟨3, [.mem 2 0, .mem 2 1], .subtype 0 2 P⟩),
   ("list", ⟨2, [isOmega 0], .list 0 1⟩),
   ("length", ⟨4, [.mem 2 0, isFun 2 1 3], .lengthOfFn 0 1 2 3⟩),
   ("quotient", ⟨2, [], .quotient 0 R⟩),
   ("quot", ⟨4, [.mem 2 0, .mem 3 0, isApp 1 2 3], .quotSound 0 2 3 R⟩),
   ("quot-self", ⟨3, [.mem 2 0, isApp 1 2 2], .quotSound 0 2 2 R⟩),
   ("same-subtype", ⟨2, [.mem 1 0], .subtype 0 1 (.mem 0 1)⟩),
   ("same-replicate", ⟨2, [.mem 1 0], .replicate 0 0 1 1⟩),
   ("choice", boundedChoice)]

-- A raw relation need not be an equivalence. Its fibers are not the
-- classes that Quot.sound identifies.
#guard (Op.quotient 0 (isApp 3 0 1)).result ==
  exs 1 [.all (biimp (.mem 0 1)
    (exs 1 [.mem 0 3, classOf (closure 0 (isApp 3 0 1)) 3 3 0 1]))]

-- Controls with the wrong index, a nonstandard OfNat instance and
-- a different value in the same fiber must not pass the reader.
theorem wrongIndex (n : Nat) (f : Fin n → Nat) (i j : Fin n) (h : i = j) :
    (Vector.ofFn f).get i = f j := h ▸ (atIndex n f i)

theorem otherStep (n : Nat) : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n+1)).val = 0 := rfl
theorem unusual (x : Fin (@OfNat.ofNat Nat 0 ⟨1⟩)) : x = x := rfl

#eval show MetaM Unit from do
  for n in [``wrongIndex, ``otherStep] do
    if (Source.FamilyReader.read (← getEnv) (← getConstInfo n).type).isSome then
      throwError "incorrect family translation of {n}"
  if (← Source.lower ``unusual).toOption.isSome then throwError "unexpected numeral"
  let .ok (_, fin) ← Source.lower ``noFin | throwError "missing Fin 0"
  let .all (.fn (.fin 0) .bool) _ := fin.statement.conclusion | throwError "lost Fin bound"
  let some step := Source.FamilyReader.read (← getEnv) (← getConstInfo ``stepVal).type
    | throwError "missing step"
  unless step == ⟨2, [isOmega 0, .mem 1 0], .stepFin 0 1⟩ do throwError "step statement"
  let some cast := Source.FamilyReader.read (← getEnv) (← getConstInfo ``castVal).type
    | throwError "missing cast"
  unless cast == ⟨4, [isOmega 0, .mem 1 0, .mem 2 0, .eq 1 2, .mem 3 1], .castType 1 2 3⟩ do
    throwError "cast statement"

#eval show IO Unit from do
  for (name,p) in examples do
    let policy := if name == "choice" then ChoicePolicy.zfc else .zfOnly
    match Family.certify policy p with
    | .error msg => throw (IO.userError s!"{name}: {(msg.take 300).toString}")
    | .ok out =>
      if name == "choice" && checkZFC .zfOnly out.val p.statement then
        throw (IO.userError "selector accepted under ZF")
      if checkZFC policy out.val (.all p.statement) then
        throw (IO.userError "modified target accepted")
  for p in [boundedChoice, ⟨3, [.mem 2 0], .castType 0 1 2⟩,
            ⟨3, [.eq 0 1, .mem 2 1], .castType 0 1 2⟩,
            ⟨4, [isFun 0 1 2, .mem 3 1], .get 0 1 2 3⟩,
            ⟨3, [.mem 2 0], .subtype 0 2 (.mem 0 2)⟩,
            ⟨4, [.mem 2 0, isFun 0 1 3], .lengthOfFn 0 1 2 3⟩,
            ⟨4, [.mem 2 0, .mem 3 0, isApp 1 3 2], .quotSound 0 2 3 (isApp 3 0 1)⟩,
            ⟨4, [isFun 0 1 2, .mem 3 0], .apply 0 1 2 3 stepFiber⟩,
            ⟨2, [], .piData 0 2 .bot⟩, ⟨2, [], .piData 0 1 (.eq 4 0)⟩] do
    if (Family.certify .zfOnly p).toOption.isSome then
      throw (IO.userError s!"accepted invalid family problem {repr p}")

end Lean2ZFC.FamilyTests
