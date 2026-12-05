import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160454_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [2, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160454_aux

theorem PEqualNP.Outside.L_meta_160454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502463420104703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_160454_aux.witness, PEqualNP.Outside.L_meta_160454_aux.basis, by decide, ?_⟩
  decide +kernel
