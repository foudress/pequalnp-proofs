import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148986_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148986_aux

theorem PEqualNP.Outside.L_meta_148986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207389963479154688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148986_aux.witness, PEqualNP.Outside.L_meta_148986_aux.basis, by decide, ?_⟩
  decide +kernel
