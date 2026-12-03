import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135311_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.not, [16]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135311_aux

theorem PEqualNP.Outside.L_meta_135311 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916149589507819319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135311_aux.witness (by decide +kernel)
