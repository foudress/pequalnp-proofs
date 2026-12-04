import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146349_aux

theorem PEqualNP.Outside.L_meta_146349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6130900017844933909 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146349_aux.witness, PEqualNP.Outside.L_meta_146349_aux.basis, by decide, ?_⟩
  decide +kernel
