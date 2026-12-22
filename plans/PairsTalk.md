# It Just Takes Two: Scaling Amortized Inference to Large Sets

Seminar outline for a PhyStat audience (statisticians and physicists)

**Paper:** Wehenkel, Kagan, Heinrich, Pollard, arXiv:2605.07972, NeurIPS 2026

**Story in one line:** Good summaries have always been the key to inference. Networks can learn them for complex data, and learning them from *pairs* is enough to use them on very large datasets.

**Format:** 90-minute slot, 45 minutes of speaking at most, then discussion. 25 slides plus backup.

**Slide rule:** one headline equation, plot, concept or result per slide. The slide title states the message. Everything under **Say** is spoken, not shown.

**Notation:** θ = parameter of interest, ψ = nuisance shared by the whole dataset, x = one observation, X = {x₁…x_N} = dataset, T(X) = summary.

## Time budget

| Section | Slides | Minutes | Clock at end |
|---|---|---|---|
| A. The question | 1-3 | 4 | 4 |
| B. Classical sufficiency | 4-8 | 9.5 | 13.5 |
| C. Likelihood-free inference | 9-11 | 6 | 19.5 |
| D. Why large N is hard | 12-14 | 5.5 | 25 |
| E. The PAIRS idea | 15-19 | 10 | 35 |
| F. Does it work? | 20-23 | 7 | 42 |
| G. Perspective | 24-25 | 3 | 45 |

If running late, skip slides 8 and 21. Protect slides 16 and 17, the central idea.

---

## Part I: Setting the stage

### A. The question

- **1. It Just Takes Two** (0.5 min)
  - **Show:** title, speaker, paper reference.

- **2. We want one parameter from many complicated observations** (2 min)
  - **Plot:** a plane with axes "number of observations N" and "complexity of one observation". The top-right corner is empty.
  - **Say:** Example: a signal fraction from many collision events that share an unknown energy scale. The talk is about reaching that corner. Give away the ending: "By the end, I hope to convince you that learning from pairs of events is enough to get there."

- **3. Two old questions, each with a classical and a neural answer** (1.5 min)
  - **Concept:** the map for Part I.

    | | Classical | Neural |
    |---|---|---|
    | **Sufficiency:** what to keep? | Fisher, Barron & Sheu | Learned summaries |
    | **Likelihood-free inference:** how to infer? | ABC, templates | Neural SBI |

  - **Say:** Without a likelihood, everything depends on the summary, so the two questions are really one.

### B. Classical sufficiency

- **4. A sufficient summary loses nothing about θ** (2 min)
  - **Equation:** p(θ | X) = p(θ | T(X))
  - **Say:** Fisher's idea (1922), in Bayesian form. Coin flips: keep the number of heads and N, forget the order.

- **5. The likelihood is a function, not a number** (2 min)
  - **Plot:** two datasets whose likelihood curves L(θ) cross at one value of θ and differ everywhere else.
  - **Say:** Knowing the likelihood, or a likelihood ratio, at one θ is not sufficient. Keeping the whole curve, up to a constant, is sufficient, but a curve is not a handful of numbers we can store. So when do a few numbers fix the whole curve?
  - **Wording for this audience:** avoid "the likelihood is not sufficient" without the qualifier. Statisticians will reply that the likelihood *function*, up to a constant, is minimal sufficient.

- **6. In exponential families, a few sums fix the whole curve** (2 min)
  - **Equation:** T(X) = Σᵢ S(xᵢ)
  - **Say:** For a Gaussian, Σx and Σx² are enough for 10 points or 10 million. Pitman-Koopman-Darmois: for iid data, under regularity conditions, only exponential families have a summary of fixed size.

- **7. With enough averaged features, we can approximate much more** (2 min)
  - **Plot:** a bumpy density approximated by exponential families with 2, 4, then 8 terms.
  - **Say:** Barron & Sheu (1991) prove convergence for smooth log-densities. Fixed-size sums can be *nearly* sufficient well beyond textbook families. How many features do we need? Slide 22 answers that for PAIRS.

- **8. A histogram is an average of per-event features** (1.5 min)
  - **Concept:** one event enters as (0, 0, 1, 0, …). Average over events to get the histogram.
  - **Say:** Physicists have always done this. It works for any N, but binning fails when x has many dimensions. Can we learn the features instead?

### C. Likelihood-free inference

- **9. No likelihood? Simulate, summarize, compare** (2 min)
  - **Concept:** a three-box flow, θ → simulated data → summary, compared with the observed summary.
  - **Say:** Simulators are easy to run, but their likelihood is an integral over everything hidden: hard process, shower, detector. Statisticians use ABC, physicists use template histograms. Both rely on a hand-picked summary, and what it loses is lost for good. Cranmer, Brehmer & Louppe (2020) prefer the name "simulation-based inference".

- **10. The neural answer: learn the posterior from simulations** (2 min)
  - **Equation:** maximize E[ log q(θ | X) ] over simulated pairs (θ, X)
  - **Say:** Neural posterior estimation, one of the routes reviewed by Cranmer et al. Train once, then get posteriors for new data almost instantly. For the frequentists: the learned posterior can also serve as a test statistic, calibrated with toys. Coverage then rests on the simulator and the calibration, and an imperfect network costs power, not validity.

- **11. The network can learn its own sufficient summary** (2 min)
  - **Equation:** maximize E[ log q(θ | T(X)) ] over both q *and* T
  - **Say:** The best T keeps the most information about θ, so the ideal optimum is sufficient. Fisher *derived* T, and we *train* it. This handles complex x. Related: BayesFlow, Chen et al. (2020).

---

## Part II: PAIRS

### D. Why large N is hard

- **12. A shared nuisance means we cannot multiply over events** (2 min)
  - **Equation:** p(X | θ) ≠ ∏ᵢ p(xᵢ | θ)
  - **Say:** Every event also teaches us about ψ, which sharpens what the others say about θ. Heinrich et al. (2024) make the case for treating the dataset as a whole.

- **13. So learn from the whole set: embed, average, infer** (2 min)
  - **Concept:** Deep Sets diagram. Each x goes through the same network t, the outputs are averaged, and the average and N give the posterior.
  - **Say:** This is slide 6 with a learned S(x). Heinrich et al. (2024) did this for event ensembles of up to about 200 events.

- **14. Training on whole sets hits a wall** (1.5 min)
  - **Plot:** training memory against N, a straight line crossing the limit of one GPU (schematic).
  - **Say:** Every training step processes all N observations of every dataset. Large N *and* complex x is still the empty corner of slide 2.

### E. The PAIRS idea

- **15. Train small, deploy large** (2.5 min)
  - **Concept:** three-step pipeline. **Pretrain** on sets of 1 and 2 → **freeze and cache** the averages of large sets → **finetune** only the posterior head on (average, N).
  - **Say:** Learning *what to keep* needs only pairs. Learning *how sharp the posterior is* needs large N, but only sees one cached vector per dataset. Nuisances are just sampled in the simulation, so adding one doesn't add a network. For the statisticians: this is not pairwise or composite likelihood. Pairs are used only to learn the summary, and inference uses the whole dataset at once.

- **16. Why one is not enough** (2 min)
  - **Plot:** two pairs on the curve t = x³: (1, 1) and (0, 1.26). Same average of x³, different average of x.
  - **Say:** To infer a Gaussian mean from one event, x³ is as good as x. Averaged over two events, it no longer gives the right answer.

- **17. Why two is enough** (2.5 min)
  - **Equation:** g(a) + g(b) = h(a + b) ⟹ g is a straight line
  - **Say:** g maps the learned feature to the true one. Pairs force it to respect addition, and only straight lines do (Cauchy). Straight lines pass through averages, so what works for 2 works for any N.

- **18. The guarantee: sufficient at two, sufficient at every N** (1.5 min)
  - **Concept:** the theorem as one sentence: "If one averaged summary is *minimal* sufficient at every N, ideal training on sets of 1 and 2 finds it, for every N."
  - **Say:** Minimal means nothing in it is wasted, even for a single event. That word matters (backup B10). Ideal means a flexible enough network, unlimited simulations and perfect optimization. How close do we get? On a Gaussian with a known answer, an embedder trained on at most two points follows the exact posterior up to N = 100,000 (backup B1).

- **19. When should an average be enough?** (1.5 min)
  - **Concept:** a scale from "exact" to "fails". Exponential family given θ and ψ → smooth and complicated (Barron & Sheu) → Uniform(0, θ), where the maximum is what matters.
  - **Say:** With a shared nuisance, an averaged sufficient summary still exists in the exact case. Pairs are guaranteed to find it only if it is also minimal at every N (backup B10). Most real problems sit in the middle, so the number of features matters and we need experiments.

### F. Does it work?

- **20. A bump hunt: PAIRS matches MCMC** (2 min)
  - **Plot:** Paper Fig. 2, posterior width against peak position.
  - **Say:** Signal fraction with unknown shared peak position, N = 100. Multiplying over events gives posteriors that are too wide, as slide 12 warned.

- **21. With images, precision keeps improving up to N = 1000** (1.5 min)
  - **Plot:** digit task only, relative error against N. PAIRS falls from 0.075 to 0.008, single-event training stops at 0.038.
  - **Say:** Average digit value from images with a shared unknown rotation. This is one of four benchmarks, and not a clean sweep: pretraining on 1-10 events does better on the circle task, and gains on molecules are small (backup B5).

- **22. How many features? About 16 are enough here** (2 min)
  - **Plot:** Paper Fig. 6, test loss against N for several embedding sizes on the digit task.
  - **Say:** This is the Barron & Sheu question from slide 7, answered by experiment. Every size improves with N, but small embeddings stay worse, and beyond 16 features there is little to gain. The theory asks for at least as many features as the sufficient statistic has. The authors read the plateau as the complexity of the problem, not of the network.

- **23. The wall is gone: more than an order of magnitude less compute** (1.5 min)
  - **Result:** bar chart of GPU-hours, PAIRS against end-to-end training at N = 1000, for circles and digits (logarithmic axis).
  - **Say:** Large speed-ups, more than an order of magnitude, with no loss of accuracy on these two tasks. Memory falls as well.

### G. Perspective

- **24. How good must a summary be when N is huge?** (1.5 min)
  - **Concept:** posterior width shrinks like 1/√N, while the error from an imperfect summary does not. Somewhere the two cross.
  - **Say:** This is the limit to watch, and a natural question for this audience. It leads into the discussion.

- **25. Two events are enough to learn what to average** (1.5 min)
  - **Plot:** the plane from slide 2, with the tested cases marked as points: Gaussian up to N = 100,000, images up to N = 1000. The corner beyond them is lightly shaded, as the direction of travel.
  - **Say:** Sufficiency says what to keep, neural SBI learns it, and pairs make it scale. The method opens the corner, and the points show how far it has been tested. Filling in the rest is where this community can help.

---

## Discussion slide (leave on screen after slide 25)

- **Precision:** how do we detect that a summary is no longer good enough at large N?
- **Coverage:** calibration averaged over the prior is not coverage at fixed θ. How should we test it?
- **Informative N:** event counts often depend on θ. What if the distribution of N changes? (Also left open by Heinrich et al. 2024.)
- **Many nuisances:** how does each approach scale to 100 or more, when most have little impact?
- **Mismodelling:** more data makes simulator errors more visible.
- **Beyond averages:** what about maximum or attention pooling?

## Backup slides

- **B1. Trained on pairs, tested to 100,000.** PAIRS against the exact Gaussian posterior. *(Paper Fig. 1)*
- **B2. Proof sketch.** N = 1 gives t* = g(t). N = 2 makes g affine. Affine maps pass through averages.
- **B3. An averaged summary does not require an exponential family.** The switch example below: one equation and one line of proof.
- **B4. Embedding size across backbones.** Sizes 1, 4, 16, 64 and 256 with a simple CNN and a ResNet, PAIRS against single-event training. *(Paper Fig. 10)*
- **B5. All four benchmarks.** Error against N for every baseline, including where PAIRS does not win. *(Paper Fig. 4)*
- **B6. Generating images.** Unseen view of a 3D scene from up to 100 others. Pixel error 0.011 → 0.004. *(Paper Fig. 7)*
- **B7. Calibration.** *(Paper Figs. 8-9)*
- **B8. Two ways to handle nuisances.** Two workflows side by side. Message: per-event NSBI is proven in a full LHC analysis, and PAIRS offers a complementary route when events and nuisances are many.

  | | Per-event ratios, then profile (ATLAS 2025) | Whole dataset, then marginalize (PAIRS) |
  |---|---|---|
  | Learned | Density ratios for each event | Summary and posterior for the dataset |
  | A new nuisance adds | Networks for each process and variation, plus one fit parameter | One more random draw in the simulator |
  | A nuisance with no impact | Still a fit parameter, unless pruned | Leaves the target posterior unchanged |
  | For each new dataset | Profile fit: about 10 minutes for a few thousand events, about 10 hours for a few million (one CPU core, ATLAS 2025, Sec. 5.4) | Embed, average, one pass through the head |
  | Strength | Explicit likelihood, familiar pulls and impacts, established on real data | Fixed number of networks, no fit |

  - **Say:** ATLAS showed that neural SBI works in a complete measurement, with over 100 nuisance parameters. That is the foundation this builds on. Both routes need the simulator to describe each variation.
- **B9. Memory and timing table.** *(Paper Tables 11-12)*
- **B10. Why "minimal" matters: signal and control events.** Signal events y ~ Normal(θ + ψ, 1), control events z ~ Normal(ψ, 1), shared offset ψ. For θ alone, storing +y or −c·z, plus the event type, is perfect on sets of 1 and 2 and fails at 3. A lone control event says nothing about θ, so no averaged summary is minimal at every N, and Theorem 1 does not apply. Remedy: pretrain on (θ, ψ) together.

---

## Corollary 2: settled

**The "only if" is false.** Checked in Coq 8.18 (`corollary2_check.v`).

- **Counterexample.** One fair switch ψ ∈ {0, 1} is shared by the whole dataset, and xᵢ ~ Normal(ψθ, 1). Then

  p(X | θ) = h(X) · ½ [ 1 + exp(θ Σxᵢ − Nθ²/2) ]

- **The averaged summary works.** The mean of x, with N, is minimal sufficient for every N ≥ 1. The model is also positive everywhere, smooth and identifiable.
- **It is not an exponential family.** In the paper's Eq. (15), log-likelihood ratios are sums over events, so for any x, y the ratio must satisfy R(x,x) R(y,y) = R(x,y)². Here, comparing θ = 1 with θ = 0, that would require (eˣ − eʸ)² = 0, which fails whenever x ≠ y.
- **How strong this is.** It rules out Eq. (15) for every dimension k and every choice of S, η, A and h, already at N = 2.
- **Also checked:** a coin version in which every quantity is finite, and the paper's own type of example, a 2D Gaussian with the precision integrated out, starting from its closed-form marginal.
- **What to say instead.** If p(x | θ, ψ) is an exponential family in x with the same S for all (θ, ψ), then ΣS(xᵢ), with N, is sufficient at every N, whatever the prior on ψ. Checked for finite priors on ψ. The same argument works with an integral.
- **Theorem 1 is not affected.** It assumes an averaged sufficient summary exists and does not use Corollary 2.
- **What Coq does not cover.** Densities are compared at every point, not "almost everywhere", and that the normal density integrates to 1 is taken as known. Smoothness is not formalized. The closed-form marginal in the 2D example is taken as given.

## Theorem 1: what "minimal" excludes

- **The theorem stands, as we read it.** Assumption (M) asks for one averaged statistic that is minimal sufficient at every N. The signal and control example violates it.
- **Why.** At N = 1 a control event carries no information on θ, so a minimal summary must ignore z. At N = 2 a signal and control pair needs z. No single per-event feature does both.
- **"Sufficient" is not enough.** The averages of (type, y, z) are sufficient at every N, yet pair training need not find them. Checked numerically, for the posterior with ψ marginalized and for the profile likelihood ratio.
- **Remedy.** Target (θ, ψ) jointly. Given both, events are iid, and for a full-rank exponential family with continuous S the averaged S is minimal sufficient at every N, so (M) holds.
- **Open.** Whether wide networks trained on θ alone fail in practice. Not yet tested.

## Other points to check

- **Numbers.** Check all of them against the PDF tables, since some were garbled in text extraction. On the molecular task the fixed-width Gaussian baseline has the best NLL, which B5 should show.
- **"No loss of accuracy" (slide 23).** Relative error at N = 1000, PAIRS vs end-to-end: circles 0.013 vs 0.016, digits 0.008 vs 0.010.
- **GPU-hours for the slide 23 plot** (paper appendix): circles 8.8 vs 202, digits 47 vs 3,119.
- **Nuisance comparison (slide 15 and B8).** Ours, not the paper's. The PAIRS column follows from the algorithm, but has not been shown with 100 or more nuisances. Keep the tone positive about ATLAS.
- **Our additions, not the paper's.** The likelihood-curve plot (5), the x³ example (16), the precision argument (24), and most of the discussion questions.

## References

- Fisher (1922), *On the mathematical foundations of theoretical statistics*
- Darmois (1935), Koopman (1936), Pitman (1936), on sufficiency and exponential families
- Barron & Sheu (1991), *Approximation of density functions by sequences of exponential families*, Ann. Statist. 19, 1347-1369
- Zaheer et al. (2017), *Deep Sets*
- Cranmer, Brehmer & Louppe (2020), *The frontier of simulation-based inference*, PNAS 117, 30055-30062, arXiv:1911.01429
- Radev et al. (2020), *BayesFlow*
- Chen et al. (2020), *Neural approximate sufficient statistics for implicit models*, arXiv:2010.10079
- Heinrich, Mishra-Sharma, Pollard & Windischhofer (2024), *Hierarchical neural simulation-based inference over event ensembles*, Transactions on Machine Learning Research, arXiv:2306.12584
- ATLAS Collaboration (2025), *An implementation of neural simulation-based inference for parameter estimation in ATLAS*, Rep. Prog. Phys. 88, 067801, arXiv:2412.01600
- ATLAS Collaboration (2025), *Measurement of off-shell Higgs boson production in the H\*→ZZ→4ℓ decay channel using a neural simulation-based inference technique*, Rep. Prog. Phys. 88, 057803, arXiv:2412.01548
- Wehenkel, Kagan, Heinrich & Pollard (2026), *It just takes two: scaling amortized inference to large sets*, NeurIPS 2026, arXiv:2605.07972
