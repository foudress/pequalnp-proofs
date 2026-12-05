import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160429_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160429_aux

theorem PEqualNP.Outside.L_meta_160429 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378344610423435264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160429_aux.witness, PEqualNP.Outside.L_meta_160429_aux.basis, by decide, ?_⟩
  decide +kernel
