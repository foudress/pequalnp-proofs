import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_132386_aux

theorem PEqualNP.Outside.L_meta_132386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223513860371962972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132386_aux.witness (by decide +kernel)
