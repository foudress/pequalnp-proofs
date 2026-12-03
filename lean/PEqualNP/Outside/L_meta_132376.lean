import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132376_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132376_aux

theorem PEqualNP.Outside.L_meta_132376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14472786600363401393 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132376_aux.witness (by decide +kernel)
