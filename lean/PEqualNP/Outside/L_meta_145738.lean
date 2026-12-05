import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145738_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145738_aux

theorem PEqualNP.Outside.L_meta_145738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413240341794162824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145738_aux.witness, PEqualNP.Outside.L_meta_145738_aux.basis, by decide, ?_⟩
  decide +kernel
