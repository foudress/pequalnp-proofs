import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171044_aux

theorem PEqualNP.Outside.L_meta_171044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18037191733165486320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_171044_aux.witness, PEqualNP.Outside.L_meta_171044_aux.basis, by decide, ?_⟩
  decide +kernel
