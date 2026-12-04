import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147206_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147206_aux

theorem PEqualNP.Outside.L_meta_147206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440763558322028736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147206_aux.witness, PEqualNP.Outside.L_meta_147206_aux.basis, by decide, ?_⟩
  decide +kernel
