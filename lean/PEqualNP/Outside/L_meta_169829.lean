import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169829_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [7, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169829_aux

theorem PEqualNP.Outside.L_meta_169829 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776187797405712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169829_aux.witness, PEqualNP.Outside.L_meta_169829_aux.basis, by decide, ?_⟩
  decide +kernel
