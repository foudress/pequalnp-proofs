import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148475_aux

theorem PEqualNP.Outside.L_meta_148475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799643661361312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148475_aux.witness, PEqualNP.Outside.L_meta_148475_aux.basis, by decide, ?_⟩
  decide +kernel
