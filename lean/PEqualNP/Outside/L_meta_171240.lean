import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171240_aux

theorem PEqualNP.Outside.L_meta_171240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17150250548074639087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_171240_aux.witness, PEqualNP.Outside.L_meta_171240_aux.basis, by decide, ?_⟩
  decide +kernel
