import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166838_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166838_aux

theorem PEqualNP.Outside.L_meta_166838 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675218548431781887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_166838_aux.witness, PEqualNP.Outside.L_meta_166838_aux.basis, by decide, ?_⟩
  decide +kernel
