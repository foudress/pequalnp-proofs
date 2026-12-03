import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132369_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 6]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132369_aux

theorem PEqualNP.Outside.L_meta_132369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433139472725158439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132369_aux.witness (by decide +kernel)
