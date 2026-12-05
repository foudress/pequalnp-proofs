import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165954_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165954_aux

theorem PEqualNP.Outside.L_meta_165954 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678129739989385215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165954_aux.witness, PEqualNP.Outside.L_meta_165954_aux.basis, by decide, ?_⟩
  decide +kernel
