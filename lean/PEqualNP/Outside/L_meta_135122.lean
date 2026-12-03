import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135122_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135122_aux

theorem PEqualNP.Outside.L_meta_135122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18371870583418126064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135122_aux.witness (by decide +kernel)
