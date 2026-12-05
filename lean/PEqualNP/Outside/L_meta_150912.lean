import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150912_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150912_aux

theorem PEqualNP.Outside.L_meta_150912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520853841244160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150912_aux.witness, PEqualNP.Outside.L_meta_150912_aux.basis, by decide, ?_⟩
  decide +kernel
