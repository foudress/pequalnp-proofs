import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144638_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144638_aux

theorem PEqualNP.Outside.L_meta_144638 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17721945939960135680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144638_aux.witness, PEqualNP.Outside.L_meta_144638_aux.basis, by decide, ?_⟩
  decide +kernel
