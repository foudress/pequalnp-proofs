import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146643_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146643_aux

theorem PEqualNP.Outside.L_meta_146643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8499829571154083839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146643_aux.witness, PEqualNP.Outside.L_meta_146643_aux.basis, by decide, ?_⟩
  decide +kernel
