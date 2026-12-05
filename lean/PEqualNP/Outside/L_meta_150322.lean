import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150322_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150322_aux

theorem PEqualNP.Outside.L_meta_150322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757414170567639039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150322_aux.witness, PEqualNP.Outside.L_meta_150322_aux.basis, by decide, ?_⟩
  decide +kernel
