import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140153_aux

theorem PEqualNP.Outside.L_meta_140153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (176609055211520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140153_aux.witness, PEqualNP.Outside.L_meta_140153_aux.basis, by decide, ?_⟩
  decide +kernel
