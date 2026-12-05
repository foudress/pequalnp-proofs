import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168304_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168304_aux

theorem PEqualNP.Outside.L_meta_168304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846275037 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168304_aux.witness, PEqualNP.Outside.L_meta_168304_aux.basis, by decide, ?_⟩
  decide +kernel
