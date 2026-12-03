import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135071_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [14, 7]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135071_aux

theorem PEqualNP.Outside.L_meta_135071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229779626840100544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135071_aux.witness (by decide +kernel)
