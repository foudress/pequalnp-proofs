import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148383_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148383_aux

theorem PEqualNP.Outside.L_meta_148383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384218033403790404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148383_aux.witness, PEqualNP.Outside.L_meta_148383_aux.basis, by decide, ?_⟩
  decide +kernel
