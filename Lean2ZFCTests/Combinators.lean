import Lean2ZFC.PureZFC.Combinators
import Lean2ZFC.PureZFC.Product
import Lean2ZFC.PureZFC.EmptyFunction
import Lean2ZFCTests.Builder

namespace Lean2ZFC.PureZFC.Tests

open Formula
open Builder

def emptyUniqueStmt : Formula := .exu (char .bot)

def pairingUniqueStmt : Formula :=
  .all (.all (.exu (char (.disj (.eq 0 3) (.eq 0 2)))))

def unionUniqueStmt : Formula :=
  .all (.exu (char (.ex (.conj (.mem 0 3) (.mem 1 0)))))

def powersetUniqueStmt : Formula :=
  .all (.exu (char (.all (.imp (.mem 0 1) (.mem 0 3)))))

#guard accepts .zfOnly emptyUniqueStmt Builder.emptyUnique
#guard accepts .zfOnly pairingUniqueStmt Builder.pairingUnique
#guard accepts .zfOnly unionUniqueStmt Builder.unionUnique
#guard accepts .zfOnly powersetUniqueStmt Builder.powersetUnique

def unitUniqueStmt : Formula :=
  .all (.imp (char .bot) (.exu (char (.eq 0 2))))

def boolUniqueStmt : Formula :=
  .all (.all (.imp (charAt 1 .bot) (.imp (charAt 0 (.eq 0 2))
    (.exu (char (.disj (.eq 0 3) (.eq 0 2)))))))

def kuratowskiUniqueStmt : Formula :=
  .all (.all (.all (.all (.imp (charAt 1 (.eq 0 4))
    (.imp (charAt 0 (.disj (.eq 0 4) (.eq 0 3)))
      (.exu (char (.disj (.eq 0 3) (.eq 0 2)))))))))

#guard accepts .zfOnly unitUniqueStmt Builder.unitUnique
#guard accepts .zfOnly boolUniqueStmt Builder.boolUnique
#guard accepts .zfOnly kuratowskiUniqueStmt Builder.kuratowskiUnique

def productUniqueStmt : Formula :=
  .all (.all (.exu (char (productPair 2 3))))

#guard accepts .zfOnly productUniqueStmt Builder.productUniqueClosed

def graphUniqueStmt : Formula :=
  .all (.all (.exu (char (.conj (productPair 2 3) (.neg .bot)))))

def fnUniqueStmt : Formula :=
  .all (.all (.exu (char (fnQ 2 3))))

def emptyFnCharacterizationStmt : Formula :=
  .all (.all (.all (.imp (charAt 2 .bot) (.biimp (fnQ 1 2) (charAt 0 .bot)))))

def emptyFnUniqueStmt : Formula :=
  .all (.all (.imp (charAt 1 .bot) (.exu (char (charAt 0 .bot)))))

#guard accepts .zfOnly graphUniqueStmt (Builder.graphUnique (.neg .bot))
#guard accepts .zfOnly fnUniqueStmt Builder.fnUnique
#guard accepts .zfOnly emptyFnCharacterizationStmt Builder.emptyFnCharacterization
#guard accepts .zfOnly emptyFnUniqueStmt Builder.emptyFnUniqueClosed

end Lean2ZFC.PureZFC.Tests
