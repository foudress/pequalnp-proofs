import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135108_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_135108_aux

theorem PEqualNP.Outside.L_meta_135108 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13815847094985588880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135108_aux.witness (by decide +kernel)
