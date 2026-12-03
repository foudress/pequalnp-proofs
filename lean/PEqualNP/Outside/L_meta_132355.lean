import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [15, 2]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132355_aux

theorem PEqualNP.Outside.L_meta_132355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4882029470951473136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132355_aux.witness (by decide +kernel)
