import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145480_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145480_aux

theorem PEqualNP.Outside.L_meta_145480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927598236496750824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145480_aux.witness, PEqualNP.Outside.L_meta_145480_aux.basis, by decide, ?_⟩
  decide +kernel
