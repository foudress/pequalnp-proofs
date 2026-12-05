import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157823_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157823_aux

theorem PEqualNP.Outside.L_meta_157823 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614317638386974720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157823_aux.witness, PEqualNP.Outside.L_meta_157823_aux.basis, by decide, ?_⟩
  decide +kernel
