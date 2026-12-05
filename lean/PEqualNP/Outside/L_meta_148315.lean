import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148315_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148315_aux

theorem PEqualNP.Outside.L_meta_148315 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043166401065200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148315_aux.witness, PEqualNP.Outside.L_meta_148315_aux.basis, by decide, ?_⟩
  decide +kernel
