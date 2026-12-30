import Lean2ZFC.PureZFC.Stats
import Lean2ZFCTests.Combinators

namespace Lean2ZFC.PureZFC.Tests

#eval ("empty", certificateStats .zfOnly emptyUniqueStmt Builder.emptyUnique)
#eval ("pairing", certificateStats .zfOnly pairingUniqueStmt Builder.pairingUnique)
#eval ("union", certificateStats .zfOnly unionUniqueStmt Builder.unionUnique)
#eval ("powerset", certificateStats .zfOnly powersetUniqueStmt Builder.powersetUnique)
#eval ("unit", certificateStats .zfOnly unitUniqueStmt Builder.unitUnique)
#eval ("bool", certificateStats .zfOnly boolUniqueStmt Builder.boolUnique)
#eval ("kuratowski", certificateStats .zfOnly kuratowskiUniqueStmt Builder.kuratowskiUnique)
#eval ("product", certificateStats .zfOnly productUniqueStmt Builder.productUniqueClosed)
#eval ("graph", certificateStats .zfOnly graphUniqueStmt (Builder.graphUnique (.neg .bot)))
#eval ("fn", certificateStats .zfOnly fnUniqueStmt Builder.fnUnique)
#eval ("emptyFnCharacterization", certificateStats .zfOnly emptyFnCharacterizationStmt Builder.emptyFnCharacterization)
#eval ("emptyFnUnique", certificateStats .zfOnly emptyFnUniqueStmt Builder.emptyFnUniqueClosed)

end Lean2ZFC.PureZFC.Tests
