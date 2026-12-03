import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135621_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135621_aux

theorem PEqualNP.Outside.L_meta_135621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446198966027161658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135621_aux.witness (by decide +kernel)
