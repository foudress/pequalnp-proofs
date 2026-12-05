import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149618_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149618_aux

theorem PEqualNP.Outside.L_meta_149618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (137438953472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149618_aux.witness, PEqualNP.Outside.L_meta_149618_aux.basis, by decide, ?_⟩
  decide +kernel
