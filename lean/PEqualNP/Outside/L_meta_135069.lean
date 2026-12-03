import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135069_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_135069_aux

theorem PEqualNP.Outside.L_meta_135069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1369356996978994336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135069_aux.witness (by decide +kernel)
