import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145183_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145183_aux

theorem PEqualNP.Outside.L_meta_145183 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38280596832649216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145183_aux.witness, PEqualNP.Outside.L_meta_145183_aux.basis, by decide, ?_⟩
  decide +kernel
