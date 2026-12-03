import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132426_aux

theorem PEqualNP.Outside.L_meta_132426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829765836762951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132426_aux.witness (by decide +kernel)
