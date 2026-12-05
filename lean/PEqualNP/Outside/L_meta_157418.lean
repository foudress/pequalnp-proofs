import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157418_aux

theorem PEqualNP.Outside.L_meta_157418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217021051090174847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157418_aux.witness, PEqualNP.Outside.L_meta_157418_aux.basis, by decide, ?_⟩
  decide +kernel
