import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134890_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [12, 11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134890_aux

theorem PEqualNP.Outside.L_meta_134890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16150154776093393151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134890_aux.witness (by decide +kernel)
