import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_134806_aux

theorem PEqualNP.Outside.L_meta_134806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427584718317004711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134806_aux.witness (by decide +kernel)
