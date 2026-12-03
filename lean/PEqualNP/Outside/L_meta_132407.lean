import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132407_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132407_aux

theorem PEqualNP.Outside.L_meta_132407 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465774028452812117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132407_aux.witness (by decide +kernel)
