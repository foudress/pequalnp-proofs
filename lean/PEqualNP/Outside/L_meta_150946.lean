import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150946_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150946_aux

theorem PEqualNP.Outside.L_meta_150946 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67554544182100096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150946_aux.witness, PEqualNP.Outside.L_meta_150946_aux.basis, by decide, ?_⟩
  decide +kernel
