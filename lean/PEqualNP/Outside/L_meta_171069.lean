import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171069_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171069_aux

theorem PEqualNP.Outside.L_meta_171069 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743386513800960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171069_aux.witness, PEqualNP.Outside.L_meta_171069_aux.basis, by decide, ?_⟩
  decide +kernel
