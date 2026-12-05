import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158361_aux

theorem PEqualNP.Outside.L_meta_158361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2351055614542610432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158361_aux.witness, PEqualNP.Outside.L_meta_158361_aux.basis, by decide, ?_⟩
  decide +kernel
