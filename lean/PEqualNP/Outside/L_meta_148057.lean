import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148057_aux

theorem PEqualNP.Outside.L_meta_148057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350760741556649898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148057_aux.witness, PEqualNP.Outside.L_meta_148057_aux.basis, by decide, ?_⟩
  decide +kernel
